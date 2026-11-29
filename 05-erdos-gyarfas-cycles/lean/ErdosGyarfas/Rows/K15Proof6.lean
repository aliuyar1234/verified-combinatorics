import ErdosGyarfas.Rows.K15Data6
import ErdosGyarfas.Rows.K15Proof5

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1344 : RowForcing.Closed 15 s1344 :=
  checked [⟨s1337,f1337⟩,⟨s1343,f1343⟩] seg1344 valid1344

theorem f1345 : RowForcing.Closed 15 s1345 :=
  checked [⟨s1344,f1344⟩] seg1345 valid1345

theorem f1346 : RowForcing.Closed 15 s1346 :=
  checked [⟨s1345,f1345⟩] seg1346 valid1346

theorem f1347 : RowForcing.Closed 15 s1347 :=
  checked [] seg1347 valid1347

theorem f1348 : RowForcing.Closed 15 s1348 :=
  checked [⟨s1347,f1347⟩] seg1348 valid1348

theorem f1349 : RowForcing.Closed 15 s1349 :=
  checked [⟨s1348,f1348⟩] seg1349 valid1349

theorem f1350 : RowForcing.Closed 15 s1350 :=
  checked [⟨s1349,f1349⟩] seg1350 valid1350

theorem f1351 : RowForcing.Closed 15 s1351 :=
  checked [] seg1351 valid1351

theorem f1352 : RowForcing.Closed 15 s1352 :=
  checked [⟨s1351,f1351⟩] seg1352 valid1352

theorem f1353 : RowForcing.Closed 15 s1353 :=
  checked [⟨s1350,f1350⟩,⟨s1352,f1352⟩] seg1353 valid1353

theorem f1354 : RowForcing.Closed 15 s1354 :=
  checked [⟨s1350,f1350⟩,⟨s1353,f1353⟩] seg1354 valid1354

theorem f1355 : RowForcing.Closed 15 s1355 :=
  checked [⟨s1350,f1350⟩,⟨s1354,f1354⟩] seg1355 valid1355

theorem f1356 : RowForcing.Closed 15 s1356 :=
  checked [⟨s1346,f1346⟩,⟨s1355,f1355⟩] seg1356 valid1356

theorem f1357 : RowForcing.Closed 15 s1357 :=
  checked [⟨s1346,f1346⟩,⟨s1356,f1356⟩] seg1357 valid1357

theorem f1358 : RowForcing.Closed 15 s1358 :=
  checked [⟨s1357,f1357⟩] seg1358 valid1358

theorem f1359 : RowForcing.Closed 15 s1359 :=
  checked [⟨s1346,f1346⟩,⟨s1358,f1358⟩] seg1359 valid1359

theorem f1360 : RowForcing.Closed 15 s1360 :=
  checked [⟨s1346,f1346⟩,⟨s1359,f1359⟩] seg1360 valid1360

theorem f1361 : RowForcing.Closed 15 s1361 :=
  checked [] seg1361 valid1361

theorem f1362 : RowForcing.Closed 15 s1362 :=
  checked [] seg1362 valid1362

theorem f1363 : RowForcing.Closed 15 s1363 :=
  checked [⟨s1362,f1362⟩] seg1363 valid1363

theorem f1364 : RowForcing.Closed 15 s1364 :=
  checked [⟨s1363,f1363⟩] seg1364 valid1364

theorem f1365 : RowForcing.Closed 15 s1365 :=
  checked [] seg1365 valid1365

theorem f1366 : RowForcing.Closed 15 s1366 :=
  checked [⟨s1365,f1365⟩] seg1366 valid1366

theorem f1367 : RowForcing.Closed 15 s1367 :=
  checked [⟨s1364,f1364⟩,⟨s1361,f1361⟩,⟨s1366,f1366⟩] seg1367 valid1367

theorem f1368 : RowForcing.Closed 15 s1368 :=
  checked [⟨s1361,f1361⟩,⟨s1367,f1367⟩] seg1368 valid1368

theorem f1369 : RowForcing.Closed 15 s1369 :=
  checked [] seg1369 valid1369

theorem f1370 : RowForcing.Closed 15 s1370 :=
  checked [] seg1370 valid1370

theorem f1371 : RowForcing.Closed 15 s1371 :=
  checked [⟨s1370,f1370⟩] seg1371 valid1371

theorem f1372 : RowForcing.Closed 15 s1372 :=
  checked [⟨s1371,f1371⟩] seg1372 valid1372

theorem f1373 : RowForcing.Closed 15 s1373 :=
  checked [] seg1373 valid1373

theorem f1374 : RowForcing.Closed 15 s1374 :=
  checked [⟨s1373,f1373⟩] seg1374 valid1374

theorem f1375 : RowForcing.Closed 15 s1375 :=
  checked [⟨s1372,f1372⟩,⟨s1369,f1369⟩,⟨s1374,f1374⟩] seg1375 valid1375

theorem f1376 : RowForcing.Closed 15 s1376 :=
  checked [⟨s1369,f1369⟩,⟨s1375,f1375⟩] seg1376 valid1376

theorem f1377 : RowForcing.Closed 15 s1377 :=
  checked [⟨s1346,f1346⟩,⟨s1368,f1368⟩,⟨s1360,f1360⟩,⟨s1376,f1376⟩] seg1377 valid1377

theorem f1378 : RowForcing.Closed 15 s1378 :=
  checked [⟨s1346,f1346⟩,⟨s1360,f1360⟩,⟨s1368,f1368⟩,⟨s1377,f1377⟩] seg1378 valid1378

theorem f1379 : RowForcing.Closed 15 s1379 :=
  checked [⟨s1346,f1346⟩,⟨s1360,f1360⟩,⟨s1378,f1378⟩] seg1379 valid1379

theorem f1380 : RowForcing.Closed 15 s1380 :=
  checked [⟨s1336,f1336⟩,⟨s1346,f1346⟩,⟨s1379,f1379⟩] seg1380 valid1380

theorem f1381 : RowForcing.Closed 15 s1381 :=
  checked [⟨s1346,f1346⟩,⟨s1380,f1380⟩] seg1381 valid1381

theorem f1382 : RowForcing.Closed 15 s1382 :=
  checked [⟨s1336,f1336⟩,⟨s1381,f1381⟩] seg1382 valid1382

theorem f1383 : RowForcing.Closed 15 s1383 :=
  checked [⟨s1382,f1382⟩] seg1383 valid1383

theorem f1384 : RowForcing.Closed 15 s1384 :=
  checked [⟨s1383,f1383⟩] seg1384 valid1384

theorem f1385 : RowForcing.Closed 15 s1385 :=
  checked [] seg1385 valid1385

theorem f1386 : RowForcing.Closed 15 s1386 :=
  checked [] seg1386 valid1386

theorem f1387 : RowForcing.Closed 15 s1387 :=
  checked [⟨s1386,f1386⟩] seg1387 valid1387

theorem f1388 : RowForcing.Closed 15 s1388 :=
  checked [⟨s1387,f1387⟩] seg1388 valid1388

theorem f1389 : RowForcing.Closed 15 s1389 :=
  checked [] seg1389 valid1389

theorem f1390 : RowForcing.Closed 15 s1390 :=
  checked [⟨s1389,f1389⟩] seg1390 valid1390

theorem f1391 : RowForcing.Closed 15 s1391 :=
  checked [⟨s1388,f1388⟩,⟨s1385,f1385⟩,⟨s1390,f1390⟩] seg1391 valid1391

theorem f1392 : RowForcing.Closed 15 s1392 :=
  checked [⟨s1385,f1385⟩,⟨s1391,f1391⟩] seg1392 valid1392

theorem f1393 : RowForcing.Closed 15 s1393 :=
  checked [⟨s1392,f1392⟩] seg1393 valid1393

theorem f1394 : RowForcing.Closed 15 s1394 :=
  checked [⟨s1393,f1393⟩] seg1394 valid1394

theorem f1395 : RowForcing.Closed 15 s1395 :=
  checked [] seg1395 valid1395

theorem f1396 : RowForcing.Closed 15 s1396 :=
  checked [] seg1396 valid1396

theorem f1397 : RowForcing.Closed 15 s1397 :=
  checked [⟨s1396,f1396⟩] seg1397 valid1397

theorem f1398 : RowForcing.Closed 15 s1398 :=
  checked [⟨s1397,f1397⟩] seg1398 valid1398

theorem f1399 : RowForcing.Closed 15 s1399 :=
  checked [] seg1399 valid1399

theorem f1400 : RowForcing.Closed 15 s1400 :=
  checked [⟨s1399,f1399⟩] seg1400 valid1400

theorem f1401 : RowForcing.Closed 15 s1401 :=
  checked [⟨s1398,f1398⟩,⟨s1395,f1395⟩,⟨s1400,f1400⟩] seg1401 valid1401

theorem f1402 : RowForcing.Closed 15 s1402 :=
  checked [⟨s1395,f1395⟩,⟨s1401,f1401⟩] seg1402 valid1402

theorem f1403 : RowForcing.Closed 15 s1403 :=
  checked [⟨s1394,f1394⟩,⟨s1402,f1402⟩] seg1403 valid1403

theorem f1404 : RowForcing.Closed 15 s1404 :=
  checked [⟨s1384,f1384⟩,⟨s1394,f1394⟩,⟨s1403,f1403⟩] seg1404 valid1404

theorem f1405 : RowForcing.Closed 15 s1405 :=
  checked [⟨s1404,f1404⟩] seg1405 valid1405

theorem f1406 : RowForcing.Closed 15 s1406 :=
  checked [⟨s1405,f1405⟩] seg1406 valid1406

theorem f1407 : RowForcing.Closed 15 s1407 :=
  checked [] seg1407 valid1407

theorem f1408 : RowForcing.Closed 15 s1408 :=
  checked [⟨s1407,f1407⟩] seg1408 valid1408

theorem f1409 : RowForcing.Closed 15 s1409 :=
  checked [⟨s1408,f1408⟩] seg1409 valid1409

theorem f1410 : RowForcing.Closed 15 s1410 :=
  checked [⟨s1409,f1409⟩] seg1410 valid1410

theorem f1411 : RowForcing.Closed 15 s1411 :=
  checked [] seg1411 valid1411

theorem f1412 : RowForcing.Closed 15 s1412 :=
  checked [⟨s1411,f1411⟩] seg1412 valid1412

theorem f1413 : RowForcing.Closed 15 s1413 :=
  checked [⟨s1410,f1410⟩,⟨s1412,f1412⟩] seg1413 valid1413

theorem f1414 : RowForcing.Closed 15 s1414 :=
  checked [⟨s1410,f1410⟩,⟨s1413,f1413⟩] seg1414 valid1414

theorem f1415 : RowForcing.Closed 15 s1415 :=
  checked [⟨s1410,f1410⟩,⟨s1414,f1414⟩] seg1415 valid1415

theorem f1416 : RowForcing.Closed 15 s1416 :=
  checked [⟨s1406,f1406⟩,⟨s1415,f1415⟩] seg1416 valid1416

theorem f1417 : RowForcing.Closed 15 s1417 :=
  checked [⟨s1406,f1406⟩,⟨s1416,f1416⟩] seg1417 valid1417

theorem f1418 : RowForcing.Closed 15 s1418 :=
  checked [⟨s1417,f1417⟩] seg1418 valid1418

theorem f1419 : RowForcing.Closed 15 s1419 :=
  checked [⟨s1406,f1406⟩,⟨s1418,f1418⟩] seg1419 valid1419

theorem f1420 : RowForcing.Closed 15 s1420 :=
  checked [⟨s1406,f1406⟩,⟨s1419,f1419⟩] seg1420 valid1420

theorem f1421 : RowForcing.Closed 15 s1421 :=
  checked [] seg1421 valid1421

theorem f1422 : RowForcing.Closed 15 s1422 :=
  checked [] seg1422 valid1422

theorem f1423 : RowForcing.Closed 15 s1423 :=
  checked [⟨s1422,f1422⟩] seg1423 valid1423

theorem f1424 : RowForcing.Closed 15 s1424 :=
  checked [⟨s1423,f1423⟩] seg1424 valid1424

theorem f1425 : RowForcing.Closed 15 s1425 :=
  checked [] seg1425 valid1425

theorem f1426 : RowForcing.Closed 15 s1426 :=
  checked [⟨s1425,f1425⟩] seg1426 valid1426

theorem f1427 : RowForcing.Closed 15 s1427 :=
  checked [⟨s1424,f1424⟩,⟨s1421,f1421⟩,⟨s1426,f1426⟩] seg1427 valid1427

theorem f1428 : RowForcing.Closed 15 s1428 :=
  checked [⟨s1421,f1421⟩,⟨s1427,f1427⟩] seg1428 valid1428

theorem f1429 : RowForcing.Closed 15 s1429 :=
  checked [⟨s1406,f1406⟩,⟨s1420,f1420⟩,⟨s1428,f1428⟩] seg1429 valid1429

theorem f1430 : RowForcing.Closed 15 s1430 :=
  checked [⟨s1406,f1406⟩,⟨s1420,f1420⟩,⟨s1429,f1429⟩] seg1430 valid1430

theorem f1431 : RowForcing.Closed 15 s1431 :=
  checked [⟨s1384,f1384⟩,⟨s1406,f1406⟩,⟨s1430,f1430⟩] seg1431 valid1431

theorem f1432 : RowForcing.Closed 15 s1432 :=
  checked [⟨s1384,f1384⟩,⟨s1406,f1406⟩,⟨s1431,f1431⟩] seg1432 valid1432

theorem f1433 : RowForcing.Closed 15 s1433 :=
  checked [⟨s1406,f1406⟩,⟨s1432,f1432⟩] seg1433 valid1433

theorem f1434 : RowForcing.Closed 15 s1434 :=
  checked [⟨s1406,f1406⟩,⟨s1433,f1433⟩] seg1434 valid1434

theorem f1435 : RowForcing.Closed 15 s1435 :=
  checked [⟨s1384,f1384⟩,⟨s1434,f1434⟩] seg1435 valid1435

theorem f1436 : RowForcing.Closed 15 s1436 :=
  checked [⟨s1384,f1384⟩,⟨s1435,f1435⟩] seg1436 valid1436

theorem f1437 : RowForcing.Closed 15 s1437 :=
  checked [⟨s1436,f1436⟩] seg1437 valid1437

theorem f1438 : RowForcing.Closed 15 s1438 :=
  checked [] seg1438 valid1438

theorem f1439 : RowForcing.Closed 15 s1439 :=
  checked [] seg1439 valid1439

theorem f1440 : RowForcing.Closed 15 s1440 :=
  checked [⟨s1439,f1439⟩] seg1440 valid1440

theorem f1441 : RowForcing.Closed 15 s1441 :=
  checked [⟨s1440,f1440⟩] seg1441 valid1441

theorem f1442 : RowForcing.Closed 15 s1442 :=
  checked [] seg1442 valid1442

theorem f1443 : RowForcing.Closed 15 s1443 :=
  checked [⟨s1442,f1442⟩] seg1443 valid1443

theorem f1444 : RowForcing.Closed 15 s1444 :=
  checked [⟨s1441,f1441⟩,⟨s1438,f1438⟩,⟨s1443,f1443⟩] seg1444 valid1444

theorem f1445 : RowForcing.Closed 15 s1445 :=
  checked [⟨s1438,f1438⟩,⟨s1444,f1444⟩] seg1445 valid1445

theorem f1446 : RowForcing.Closed 15 s1446 :=
  checked [⟨s1445,f1445⟩] seg1446 valid1446

theorem f1447 : RowForcing.Closed 15 s1447 :=
  checked [⟨s1446,f1446⟩] seg1447 valid1447

theorem f1448 : RowForcing.Closed 15 s1448 :=
  checked [] seg1448 valid1448

theorem f1449 : RowForcing.Closed 15 s1449 :=
  checked [] seg1449 valid1449

theorem f1450 : RowForcing.Closed 15 s1450 :=
  checked [⟨s1449,f1449⟩] seg1450 valid1450

theorem f1451 : RowForcing.Closed 15 s1451 :=
  checked [⟨s1450,f1450⟩] seg1451 valid1451

theorem f1452 : RowForcing.Closed 15 s1452 :=
  checked [] seg1452 valid1452

theorem f1453 : RowForcing.Closed 15 s1453 :=
  checked [⟨s1452,f1452⟩] seg1453 valid1453

theorem f1454 : RowForcing.Closed 15 s1454 :=
  checked [⟨s1451,f1451⟩,⟨s1453,f1453⟩] seg1454 valid1454

theorem f1455 : RowForcing.Closed 15 s1455 :=
  checked [⟨s1448,f1448⟩,⟨s1454,f1454⟩] seg1455 valid1455

theorem f1456 : RowForcing.Closed 15 s1456 :=
  checked [⟨s1455,f1455⟩] seg1456 valid1456

theorem f1457 : RowForcing.Closed 15 s1457 :=
  checked [⟨s1456,f1456⟩] seg1457 valid1457

theorem f1458 : RowForcing.Closed 15 s1458 :=
  checked [] seg1458 valid1458

theorem f1459 : RowForcing.Closed 15 s1459 :=
  checked [] seg1459 valid1459

theorem f1460 : RowForcing.Closed 15 s1460 :=
  checked [⟨s1459,f1459⟩] seg1460 valid1460

theorem f1461 : RowForcing.Closed 15 s1461 :=
  checked [⟨s1460,f1460⟩] seg1461 valid1461

theorem f1462 : RowForcing.Closed 15 s1462 :=
  checked [] seg1462 valid1462

theorem f1463 : RowForcing.Closed 15 s1463 :=
  checked [⟨s1462,f1462⟩] seg1463 valid1463

theorem f1464 : RowForcing.Closed 15 s1464 :=
  checked [⟨s1461,f1461⟩,⟨s1458,f1458⟩,⟨s1463,f1463⟩] seg1464 valid1464

theorem f1465 : RowForcing.Closed 15 s1465 :=
  checked [⟨s1458,f1458⟩,⟨s1464,f1464⟩] seg1465 valid1465

theorem f1466 : RowForcing.Closed 15 s1466 :=
  checked [⟨s1447,f1447⟩,⟨s1457,f1457⟩,⟨s1465,f1465⟩] seg1466 valid1466

theorem f1467 : RowForcing.Closed 15 s1467 :=
  checked [⟨s1447,f1447⟩,⟨s1466,f1466⟩] seg1467 valid1467

theorem f1468 : RowForcing.Closed 15 s1468 :=
  checked [⟨s1437,f1437⟩,⟨s1467,f1467⟩] seg1468 valid1468

theorem f1469 : RowForcing.Closed 15 s1469 :=
  checked [⟨s1468,f1468⟩] seg1469 valid1469

theorem f1470 : RowForcing.Closed 15 s1470 :=
  checked [⟨s1469,f1469⟩] seg1470 valid1470

theorem f1471 : RowForcing.Closed 15 s1471 :=
  checked [] seg1471 valid1471

theorem f1472 : RowForcing.Closed 15 s1472 :=
  checked [⟨s1471,f1471⟩] seg1472 valid1472

theorem f1473 : RowForcing.Closed 15 s1473 :=
  checked [⟨s1472,f1472⟩] seg1473 valid1473

theorem f1474 : RowForcing.Closed 15 s1474 :=
  checked [⟨s1473,f1473⟩] seg1474 valid1474

theorem f1475 : RowForcing.Closed 15 s1475 :=
  checked [] seg1475 valid1475

theorem f1476 : RowForcing.Closed 15 s1476 :=
  checked [] seg1476 valid1476

theorem f1477 : RowForcing.Closed 15 s1477 :=
  checked [⟨s1476,f1476⟩] seg1477 valid1477

theorem f1478 : RowForcing.Closed 15 s1478 :=
  checked [⟨s1475,f1475⟩,⟨s1477,f1477⟩] seg1478 valid1478

theorem f1479 : RowForcing.Closed 15 s1479 :=
  checked [⟨s1478,f1478⟩] seg1479 valid1479

theorem f1480 : RowForcing.Closed 15 s1480 :=
  checked [⟨s1479,f1479⟩] seg1480 valid1480

theorem f1481 : RowForcing.Closed 15 s1481 :=
  checked [] seg1481 valid1481

theorem f1482 : RowForcing.Closed 15 s1482 :=
  checked [] seg1482 valid1482

theorem f1483 : RowForcing.Closed 15 s1483 :=
  checked [⟨s1482,f1482⟩] seg1483 valid1483

theorem f1484 : RowForcing.Closed 15 s1484 :=
  checked [⟨s1481,f1481⟩,⟨s1483,f1483⟩] seg1484 valid1484

theorem f1485 : RowForcing.Closed 15 s1485 :=
  checked [⟨s1484,f1484⟩] seg1485 valid1485

theorem f1486 : RowForcing.Closed 15 s1486 :=
  checked [⟨s1485,f1485⟩] seg1486 valid1486

theorem f1487 : RowForcing.Closed 15 s1487 :=
  checked [] seg1487 valid1487

theorem f1488 : RowForcing.Closed 15 s1488 :=
  checked [⟨s1487,f1487⟩] seg1488 valid1488

theorem f1489 : RowForcing.Closed 15 s1489 :=
  checked [⟨s1488,f1488⟩] seg1489 valid1489

theorem f1490 : RowForcing.Closed 15 s1490 :=
  checked [⟨s1489,f1489⟩] seg1490 valid1490

theorem f1491 : RowForcing.Closed 15 s1491 :=
  checked [] seg1491 valid1491

theorem f1492 : RowForcing.Closed 15 s1492 :=
  checked [⟨s1491,f1491⟩] seg1492 valid1492

theorem f1493 : RowForcing.Closed 15 s1493 :=
  checked [⟨s1490,f1490⟩,⟨s1492,f1492⟩] seg1493 valid1493

theorem f1494 : RowForcing.Closed 15 s1494 :=
  checked [⟨s1490,f1490⟩,⟨s1493,f1493⟩] seg1494 valid1494

theorem f1495 : RowForcing.Closed 15 s1495 :=
  checked [⟨s1490,f1490⟩,⟨s1494,f1494⟩] seg1495 valid1495

theorem f1496 : RowForcing.Closed 15 s1496 :=
  checked [⟨s1486,f1486⟩,⟨s1495,f1495⟩] seg1496 valid1496

theorem f1497 : RowForcing.Closed 15 s1497 :=
  checked [⟨s1486,f1486⟩,⟨s1496,f1496⟩] seg1497 valid1497

theorem f1498 : RowForcing.Closed 15 s1498 :=
  checked [⟨s1497,f1497⟩] seg1498 valid1498

theorem f1499 : RowForcing.Closed 15 s1499 :=
  checked [⟨s1486,f1486⟩,⟨s1498,f1498⟩] seg1499 valid1499

theorem f1500 : RowForcing.Closed 15 s1500 :=
  checked [⟨s1486,f1486⟩,⟨s1499,f1499⟩] seg1500 valid1500

theorem f1501 : RowForcing.Closed 15 s1501 :=
  checked [] seg1501 valid1501

theorem f1502 : RowForcing.Closed 15 s1502 :=
  checked [] seg1502 valid1502

theorem f1503 : RowForcing.Closed 15 s1503 :=
  checked [⟨s1502,f1502⟩] seg1503 valid1503

theorem f1504 : RowForcing.Closed 15 s1504 :=
  checked [⟨s1501,f1501⟩,⟨s1503,f1503⟩] seg1504 valid1504

theorem f1505 : RowForcing.Closed 15 s1505 :=
  checked [] seg1505 valid1505

end ErdosGyarfas.Rows.K15
